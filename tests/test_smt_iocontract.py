import z3
from z3.z3util import get_vars

from pacti.contracts import SmtIoContract
from pacti.iocontract import Var
from pacti.terms.smt.smt import SmtTerm, SmtTermList


def test_boolean_contract_composition() -> None:
    i, o, op = z3.Bools("i o op")
    first = SmtIoContract.from_z3_terms(
        input_vars=["i"],
        output_vars=["o"],
        assumptions=[i == z3.BoolVal(True)],
        guarantees=[o == i],
    )
    second = SmtIoContract.from_z3_terms(
        input_vars=["o"],
        output_vars=["op"],
        assumptions=[o == z3.BoolVal(True)],
        guarantees=[op == o],
    )

    result = first.compose(second)

    assert Var("o") not in result.a.vars + result.g.vars
    assert Var("i") in result.a.vars + result.g.vars
    assert Var("op") in result.g.vars


def test_mixed_boolean_real_contract_composition() -> None:
    enabled = z3.Bool("enabled")
    level = z3.Real("level")
    active = z3.Bool("active")
    first = SmtIoContract.from_z3_terms(
        input_vars=["enabled"],
        output_vars=["level"],
        assumptions=[],
        guarantees=[level == z3.If(enabled, z3.RealVal(1), z3.RealVal(0))],
    )
    second = SmtIoContract.from_z3_terms(
        input_vars=["level"],
        output_vars=["active"],
        assumptions=[level >= 0],
        guarantees=[active == (level > 0)],
    )

    result = first.compose(second)

    result_vars = {
        variable.decl().name(): variable
        for term in result.g.terms
        for variable in get_vars(term.expression)
    }
    expected = SmtTermList([SmtTerm(active == enabled)])
    assert result.g.refines(expected) and expected.refines(result.g)
    assert "level" not in result_vars
    assert result_vars["enabled"].sort() == z3.BoolSort()
    assert result_vars["active"].sort() == z3.BoolSort()


def test_mixed_boolean_real_contract_quotient() -> None:
    enabled = z3.Bool("quotient_enabled")
    level = z3.Real("quotient_level")
    output = z3.Real("quotient_output")
    target = SmtIoContract.from_z3_terms(
        input_vars=["quotient_enabled"],
        output_vars=["quotient_output"],
        assumptions=[],
        guarantees=[output == z3.If(enabled, z3.RealVal(2), z3.RealVal(0))],
    )
    known = SmtIoContract.from_z3_terms(
        input_vars=["quotient_enabled"],
        output_vars=["quotient_level"],
        assumptions=[],
        guarantees=[level == z3.If(enabled, z3.RealVal(1), z3.RealVal(0))],
    )

    residual = target.quotient(known)
    residual_vars = {
        variable.decl().name(): variable
        for term in residual.a.terms + residual.g.terms
        for variable in get_vars(term.expression)
    }

    assert "quotient_enabled" not in residual_vars
    assert residual_vars["quotient_level"].sort() == z3.RealSort()
    assert residual_vars["quotient_output"].sort() == z3.RealSort()
    assert known.compose(residual).refines(target)


def test_term_list_eliminates_mixed_boolean_real_and_integer_variables() -> None:
    flag = z3.Bool("flag")
    temperature = z3.Real("temperature")
    count = z3.Int("count")
    target = SmtTermList([SmtTerm(z3.And(flag, temperature > z3.ToReal(count)))])

    projected, _ = target.elim_vars_by_relaxing(
        SmtTermList(), [Var("flag"), Var("temperature"), Var("count")], simplify=False
    )

    assert len(projected.terms) == 1
    assert z3.is_true(z3.simplify(projected.terms[0].expression))


def test_term_rename_and_behavior_substitution_preserve_sorts() -> None:
    flag = z3.Bool("flag")
    temperature = z3.Real("temperature")
    count = z3.Int("count")
    term = SmtTerm(z3.And(flag, temperature > z3.ToReal(count)))

    renamed = term.rename_variable(Var("flag"), Var("enabled"))

    assert Var("enabled") in renamed.vars
    assert Var("flag") not in renamed.vars
    assert term.contains_behavior({Var("flag"): True, Var("temperature"): 2.5, Var("count"): 2})
    assert not term.contains_behavior(
        {Var("flag"): False, Var("temperature"): 2.5, Var("count"): 2}
    )


def test_composition_keeps_links_between_terms_through_hidden_variable() -> None:
    i, h, o, p = z3.Reals("i h o p")
    first = SmtIoContract.from_z3_terms(
        input_vars=["i"],
        output_vars=["h", "o"],
        assumptions=[],
        guarantees=[h == i, o == h],
    )
    second = SmtIoContract.from_z3_terms(
        input_vars=["h"],
        output_vars=["p"],
        assumptions=[],
        guarantees=[p >= h],
    )
    expected = SmtIoContract.from_z3_terms(
        input_vars=["i"],
        output_vars=["o", "p"],
        assumptions=[],
        guarantees=[o == i, p >= i],
    )

    result = first.compose(second)

    assert Var("h") not in result.a.vars + result.g.vars
    assert result.refines(expected)
