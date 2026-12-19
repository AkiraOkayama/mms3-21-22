-- Statements and axioms of the listed theorems.
-- Run: lake env lean Audit.lean
-- Expected axioms: a subset of [propext, Classical.choice, Quot.sound].
import FairDivision.Alpha3.R2122.End
import FairDivision.Alpha3.R2122.Tight

#check @FairDivision.Alpha3.R2122.mms_three_21_22
#print axioms FairDivision.Alpha3.R2122.mms_three_21_22

#check @FairDivision.Alpha3.R2122.stuck_gt21
#print axioms FairDivision.Alpha3.R2122.stuck_gt21

#check @FairDivision.Alpha3.R2122.Pair.gt21
#print axioms FairDivision.Alpha3.R2122.Pair.gt21

#check @FairDivision.Alpha3.R2122.gpair
#print axioms FairDivision.Alpha3.R2122.gpair

#check @FairDivision.Alpha3.R2122.lemma3a
#print axioms FairDivision.Alpha3.R2122.lemma3a

#check @FairDivision.Alpha3.R2122.lemma3b
#print axioms FairDivision.Alpha3.R2122.lemma3b

#check @FairDivision.Alpha3.R2122.rowSmall
#print axioms FairDivision.Alpha3.R2122.rowSmall

#check @FairDivision.Alpha3.R2122.Tight.tight_pair
#print axioms FairDivision.Alpha3.R2122.Tight.tight_pair

#check @FairDivision.Alpha3.R2122.Tight.stuck_nat
#print axioms FairDivision.Alpha3.R2122.Tight.stuck_nat

#check @FairDivision.Alpha3.R2122.Tight.tight_stuck
#print axioms FairDivision.Alpha3.R2122.Tight.tight_stuck

#check @FairDivision.Alpha3.R2122.Tight.tight_t_rej
#print axioms FairDivision.Alpha3.R2122.Tight.tight_t_rej

#check @FairDivision.Alpha3.R2122.Tight.tight_at_21
#print axioms FairDivision.Alpha3.R2122.Tight.tight_at_21
