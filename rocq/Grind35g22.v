(* ================================================================= *)
(* Phase 67: CASCADE67 segments CASCADE67ag. *)
(* ================================================================= *)

Require Import List Bool Arith Lia ZArith.
Import ListNotations.
Require Import TM Sections Mirror TokenPass Recoord Era Esc Dev
               Grind Grind2 Grind3 Grind4 Grind5 Grind6 Grind7 Grind8
               Grind9 Grind10 Grind11 Grind12 Grind13 Grind14 Grind15
               Grind16 Grind17 Grind18 Grind19 Grind20 Grind21 Grind22
               Grind23 Grind24 Grind25 Grind26 Grind26a Grind26b
               Grind26c Grind26d Grind26e Grind26f Grind26g Grind27a
               Grind27b Grind27c Grind27d Grind27e Grind27f Grind27g
               Grind35e25 Grind35e31 Grind35e32 Grind35e38 Grind35g21.

(* Section equality: componentwise, arithmetic leaves by lia.      *)
Ltac sec_eq :=
  repeat (first [ solve [reflexivity] | solve [lia] | f_equal ]).

(* Closed-numeral arithmetic: literals >= 7426 are parsed as       *)
(* Nat.of_num_uint atoms, which lia cannot relate to variables;    *)
(* for purely closed <= goals the boolean check decides them.      *)
Ltac closearith :=
  first [ lia
        | cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc];
          try (rewrite !Nat.tail_mul_spec); nia ].

Lemma CASCADE67ag : forall w,
  hsteps (HB [1071; 373; 264; 44; 20] 99108 1 194669 ((357719, 2) :: (1, 1) :: repeat (1, 2) 925766 ++ (13242013, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)
         (HB [99108; 1071; 373; 264; 44; 20] 194668 1 357718 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 925766 ++ (13242013, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
Proof.
  intro w.
  (* step 801: sTUP *)
  apply (hsteps_trans _ (HC [1071; 373; 264; 44; 20] 99108 194668 2 ((357717, 2) :: (1, 1) :: repeat (1, 2) 925766 ++ (13242013, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X149.
    rewrite NUM67X150.
    apply (sTUP [1071; 373; 264; 44; 20] 99108 194669 357719 2 ((1, 1) :: repeat (1, 2) 925766 ++ (13242013, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 802: hGRIND_even 97332 *)
  apply (hsteps_trans _ (HB [1071; 373; 264; 44; 20] 99107 1 194668 ((2, 2) :: (357717, 2) :: (1, 1) :: repeat (1, 2) 925766 ++ (13242013, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X151.
    rewrite NUM67X152.
    apply (hGRIND_even 97332 [1071; 373; 264; 44; 20] 99107 ((357717, 2) :: (1, 1) :: repeat (1, 2) 925766 ++ (13242013, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 803: P TUP2_1 *)
  apply (hsteps_trans _ (HC [99108; 1071; 373; 264; 44; 20] 194668 1 2 ((357715, 2) :: (1, 1) :: repeat (1, 2) 925766 ++ (13242013, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X153.
    rewrite NUM67X154.
    apply (sTUP2_1 [1071; 373; 264; 44; 20] 99107 194667 357717 ((1, 1) :: repeat (1, 2) 925766 ++ (13242013, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 804: P TDN *)
  apply (hsteps_trans _ (HB [99108; 1071; 373; 264; 44; 20] 194668 1 4 ((357715, 2) :: (1, 1) :: repeat (1, 2) 925766 ++ (13242013, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    apply (sTDN [99108; 1071; 373; 264; 44; 20] 194668 ((357715, 2) :: (1, 1) :: repeat (1, 2) 925766 ++ (13242013, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
  }
  (* step 805: sTUP *)
  apply (hsteps_trans _ (HC [99108; 1071; 373; 264; 44; 20] 194668 3 2 ((357713, 2) :: (1, 1) :: repeat (1, 2) 925766 ++ (13242013, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X155.
    apply (sTUP [99108; 1071; 373; 264; 44; 20] 194668 4 357715 2 ((1, 1) :: repeat (1, 2) 925766 ++ (13242013, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 806: CLEANG_odd 178855 *)
  rewrite NUM67X156.
  rewrite NUM67X157.
  replace (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 925766 ++ (13242013, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) with ((1, 2) :: (1, 1) :: repeat (1, 2) 925766 ++ (13242013, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) by sec_eq.
  apply (CLEANG_odd 178855 [99108; 1071; 373; 264; 44; 20] 194668 ((1, 1) :: repeat (1, 2) 925766 ++ (13242013, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
Qed.

(* CASCADE67ah: steps 807-807 of the CASCADE67 chain. *)
