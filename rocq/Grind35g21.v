(* ================================================================= *)
(* Phase 67: CASCADE67 segments CASCADE67af. *)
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
               Grind35g20.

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

Lemma CASCADE67af : forall w,
  hsteps (HB [1071; 373; 264; 44; 20] 6736 1 9925 (repeat (1, 2) 92372 ++ (357719, 2) :: (1, 1) :: repeat (1, 2) 925766 ++ (13242013, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)
         (HB [1071; 373; 264; 44; 20] 99108 1 194669 ((357719, 2) :: (1, 1) :: repeat (1, 2) 925766 ++ (13242013, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
Proof.
  intro w.
  replace 99108 with (6736 + 92372)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 194669 with (9925 + 2 * 92372)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 800: M pop12 (92372,) *)
  apply (pop12 92372 [1071; 373; 264; 44; 20] 6736 9925 ((357719, 2) :: (1, 1) :: repeat (1, 2) 925766 ++ (13242013, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
Qed.

(* CASCADE67ag: steps 801-806 of the CASCADE67 chain. *)
