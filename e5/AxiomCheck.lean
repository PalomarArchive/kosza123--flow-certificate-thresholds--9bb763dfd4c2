module

public import Solution

/- Port to Lean 4.35.0 modules for E5, December 2026. See NOTICE for provenance. -/
@[expose] public section


#check SapioMorpheus.Quinary.no_perfect_quinary_sequence
#check SapioMorpheus.Quinary.no_circulant_butson_hadamard
#check SapioMorpheus.Quinary.exists_perfect_quinary_sequence_iff
#check OAI.CirculantHadamard.QuinaryWitness.perfect_quinary_sequence_length_five

#print axioms SapioMorpheus.Quinary.no_perfect_quinary_sequence
#print axioms SapioMorpheus.Quinary.no_circulant_butson_hadamard
#print axioms SapioMorpheus.Quinary.exists_perfect_quinary_sequence_iff
#print axioms OAI.CirculantHadamard.QuinaryWitness.perfect_quinary_sequence_length_five

#print axioms OAI.CirculantHadamard.QuinaryAlternating.U_eq_one
#print axioms OAI.CirculantHadamard.QuinaryNormalization.paired_order
#print axioms OAI.CirculantHadamard.QuinaryNormalization.paired_firstOrder
#print axioms OAI.CirculantHadamard.QuinaryFirstDigit.actual_signed_sum
#print axioms OAI.CirculantHadamard.QuinaryLocalDigits.val_two_digits
#print axioms SapioMorpheus.Quinary.character_moment_two

#print axioms E5Example.no_quinary_circulant
#print axioms E5Example.no_quinary_shift
#print axioms PalomarE5.quinary_iff
#print axioms PalomarE5.no_shift_invariant_butson
