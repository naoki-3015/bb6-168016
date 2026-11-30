(* ================================================================= *)
(* Phase 72: CASCADE72 segments CASCADE72bq. *)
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
               Grind40g39.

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

Lemma CASCADE72bq : forall w,
  hsteps (HB [546217; 79061; 40908; 3530; 678; 103; 54; 0] 853486 1 426456 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 3370699 ++ (9432536, 2) :: (1, 1) :: repeat (1, 2) 22573638 ++ (161636693, 2) :: (1, 1) :: repeat (1, 2) 442496460 ++ (273761861, 2) :: (1, 1) :: repeat (1, 2) 2589186773 ++ (21744689052, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1)
         (HB [546217; 79061; 40908; 3530; 678; 103; 54; 0] 853487 1 426458 ((1, 1) :: repeat (1, 2) 3370699 ++ (9432536, 2) :: (1, 1) :: repeat (1, 2) 22573638 ++ (161636693, 2) :: (1, 1) :: repeat (1, 2) 442496460 ++ (273761861, 2) :: (1, 1) :: repeat (1, 2) 2589186773 ++ (21744689052, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1).
Proof.
  intro w.
  replace 853487 with (853486 + 1)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 426458 with (426456 + 2 * 1)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 2139: M pop12 (1,) *)
  apply (pop12 1 [546217; 79061; 40908; 3530; 678; 103; 54; 0] 853486 426456 ((1, 1) :: repeat (1, 2) 3370699 ++ (9432536, 2) :: (1, 1) :: repeat (1, 2) 22573638 ++ (161636693, 2) :: (1, 1) :: repeat (1, 2) 442496460 ++ (273761861, 2) :: (1, 1) :: repeat (1, 2) 2589186773 ++ (21744689052, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1); closearith.
Qed.

(* CASCADE72br: steps 2140-2140 of the CASCADE72 chain. *)
