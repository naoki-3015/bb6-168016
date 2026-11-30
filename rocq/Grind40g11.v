(* ================================================================= *)
(* Phase 72: CASCADE72 segments CASCADE72t. *)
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
               Grind40g10.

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

Lemma CASCADE72t : forall w,
  hsteps (HB [213797; 130123; 15145; 3711; 2204; 317; 40; 14; 5] 189497 1 3 (repeat (1, 2) 601526 ++ (86610, 2) :: (1, 1) :: repeat (1, 2) 2721262 ++ (18994438, 2) :: (1, 1) :: repeat (1, 2) 221248228 ++ (1158754783, 2) :: (1, 1) :: repeat (1, 2) 2589186773 ++ (21744689052, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1)
         (HB [213797; 130123; 15145; 3711; 2204; 317; 40; 14; 5] 791023 1 1203055 ((86610, 2) :: (1, 1) :: repeat (1, 2) 2721262 ++ (18994438, 2) :: (1, 1) :: repeat (1, 2) 221248228 ++ (1158754783, 2) :: (1, 1) :: repeat (1, 2) 2589186773 ++ (21744689052, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1).
Proof.
  intro w.
  replace 791023 with (189497 + 601526)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 1203055 with (3 + 2 * 601526)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 667: M pop12 (601526,) *)
  apply (pop12 601526 [213797; 130123; 15145; 3711; 2204; 317; 40; 14; 5] 189497 3 ((86610, 2) :: (1, 1) :: repeat (1, 2) 2721262 ++ (18994438, 2) :: (1, 1) :: repeat (1, 2) 221248228 ++ (1158754783, 2) :: (1, 1) :: repeat (1, 2) 2589186773 ++ (21744689052, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1); closearith.
Qed.

(* CASCADE72u: steps 668-674 of the CASCADE72 chain. *)
