(* ================================================================= *)
(* Phase 72: CASCADE72 segments CASCADE72bi. *)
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
               Grind40g35.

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

Lemma CASCADE72bi : forall w,
  hsteps (HB [14617; 6093; 3260; 259; 93; 50; 14; 5] 28556 1 45105 (repeat (1, 2) 190818 ++ (1279943, 2) :: (1, 1) :: repeat (1, 2) 3370699 ++ (9432536, 2) :: (1, 1) :: repeat (1, 2) 22573638 ++ (161636693, 2) :: (1, 1) :: repeat (1, 2) 442496460 ++ (273761861, 2) :: (1, 1) :: repeat (1, 2) 2589186773 ++ (21744689052, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1)
         (HB [14617; 6093; 3260; 259; 93; 50; 14; 5] 219374 1 426741 ((1279943, 2) :: (1, 1) :: repeat (1, 2) 3370699 ++ (9432536, 2) :: (1, 1) :: repeat (1, 2) 22573638 ++ (161636693, 2) :: (1, 1) :: repeat (1, 2) 442496460 ++ (273761861, 2) :: (1, 1) :: repeat (1, 2) 2589186773 ++ (21744689052, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1).
Proof.
  intro w.
  replace 219374 with (28556 + 190818)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 426741 with (45105 + 2 * 190818)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 1878: M pop12 (190818,) *)
  apply (pop12 190818 [14617; 6093; 3260; 259; 93; 50; 14; 5] 28556 45105 ((1279943, 2) :: (1, 1) :: repeat (1, 2) 3370699 ++ (9432536, 2) :: (1, 1) :: repeat (1, 2) 22573638 ++ (161636693, 2) :: (1, 1) :: repeat (1, 2) 442496460 ++ (273761861, 2) :: (1, 1) :: repeat (1, 2) 2589186773 ++ (21744689052, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1); closearith.
Qed.

(* CASCADE72bj: steps 1879-1934 of the CASCADE72 chain. *)
