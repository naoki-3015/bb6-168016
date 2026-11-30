(* ================================================================= *)
(* Phase 72: CASCADE72 segments CASCADE72bo. *)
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
               Grind40g37.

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

Lemma CASCADE72bo : forall w,
  hsteps (HB [79061; 40908; 3530; 678; 103; 54; 0] 119475 1 3 (repeat (1, 2) 426742 ++ (426457, 2) :: (1, 1) :: repeat (1, 2) 3370699 ++ (9432536, 2) :: (1, 1) :: repeat (1, 2) 22573638 ++ (161636693, 2) :: (1, 1) :: repeat (1, 2) 442496460 ++ (273761861, 2) :: (1, 1) :: repeat (1, 2) 2589186773 ++ (21744689052, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1)
         (HB [79061; 40908; 3530; 678; 103; 54; 0] 546217 1 853487 ((426457, 2) :: (1, 1) :: repeat (1, 2) 3370699 ++ (9432536, 2) :: (1, 1) :: repeat (1, 2) 22573638 ++ (161636693, 2) :: (1, 1) :: repeat (1, 2) 442496460 ++ (273761861, 2) :: (1, 1) :: repeat (1, 2) 2589186773 ++ (21744689052, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1).
Proof.
  intro w.
  replace 546217 with (119475 + 426742)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 853487 with (3 + 2 * 426742)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 2132: M pop12 (426742,) *)
  apply (pop12 426742 [79061; 40908; 3530; 678; 103; 54; 0] 119475 3 ((426457, 2) :: (1, 1) :: repeat (1, 2) 3370699 ++ (9432536, 2) :: (1, 1) :: repeat (1, 2) 22573638 ++ (161636693, 2) :: (1, 1) :: repeat (1, 2) 442496460 ++ (273761861, 2) :: (1, 1) :: repeat (1, 2) 2589186773 ++ (21744689052, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1); closearith.
Qed.

(* CASCADE72bp: steps 2133-2138 of the CASCADE72 chain. *)
