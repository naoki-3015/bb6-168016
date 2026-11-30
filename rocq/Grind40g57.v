(* ================================================================= *)
(* Phase 72: CASCADE72 segments CASCADE72ct. *)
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
               Grind40e191 Grind40e216 Grind40g56.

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

Lemma CASCADE72ct : forall w,
  hsteps (HB [1430714; 186476; 36613; 8717; 4938; 1067; 705; 93; 50; 14; 5] 2436719 1 788754 ((1, 1) :: repeat (1, 2) 7167857 ++ (17670457, 2) :: (1, 1) :: repeat (1, 2) 45147280 ++ (71342131, 2) :: (1, 1) :: repeat (1, 2) 442496460 ++ (273761861, 2) :: (1, 1) :: repeat (1, 2) 2589186773 ++ (21744689052, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1)
         (HB [1430714; 186476; 36613; 8717; 4938; 1067; 705; 93; 50; 14; 5] 2436720 1 788755 (repeat (1, 2) 7167857 ++ (17670457, 2) :: (1, 1) :: repeat (1, 2) 45147280 ++ (71342131, 2) :: (1, 1) :: repeat (1, 2) 442496460 ++ (273761861, 2) :: (1, 1) :: repeat (1, 2) 2589186773 ++ (21744689052, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1).
Proof.
  intro w.
  (* step 3023: P POP *)
  rewrite NUM72X349.
  rewrite NUM72X350.
  apply (sPOP1 [1430714; 186476; 36613; 8717; 4938; 1067; 705; 93; 50; 14; 5] 2436719 788754 (repeat (1, 2) 7167857 ++ (17670457, 2) :: (1, 1) :: repeat (1, 2) 45147280 ++ (71342131, 2) :: (1, 1) :: repeat (1, 2) 442496460 ++ (273761861, 2) :: (1, 1) :: repeat (1, 2) 2589186773 ++ (21744689052, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1); closearith.
Qed.

(* CASCADE72cu: steps 3024-3024 of the CASCADE72 chain. *)
