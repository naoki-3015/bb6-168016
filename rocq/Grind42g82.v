(* ================================================================= *)
(* Phase 74: CASCADE74 segments CASCADE74eg. *)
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
               Grind42g81.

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

Lemma CASCADE74eg : forall w,
  hsteps (HB [66917; 12453; 6426; 694; 185; 122; 20; 0] 113564 1 75683 (repeat (1, 2) 442092 ++ (440050, 2) :: (1, 1) :: repeat (1, 2) 3277526 ++ (1858452, 2) :: (1, 1) :: repeat (1, 2) 20972654 ++ (9026498, 2) :: (1, 1) :: repeat (1, 2) 160223670 ++ (141986630, 2) :: (1, 1) :: repeat (1, 2) 1063064057 ++ (5278472388, 2) :: (1, 1) :: repeat (1, 2) 11736964962 ++ (122078095007, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1)
         (HB [66917; 12453; 6426; 694; 185; 122; 20; 0] 555656 1 959867 ((440050, 2) :: (1, 1) :: repeat (1, 2) 3277526 ++ (1858452, 2) :: (1, 1) :: repeat (1, 2) 20972654 ++ (9026498, 2) :: (1, 1) :: repeat (1, 2) 160223670 ++ (141986630, 2) :: (1, 1) :: repeat (1, 2) 1063064057 ++ (5278472388, 2) :: (1, 1) :: repeat (1, 2) 11736964962 ++ (122078095007, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1).
Proof.
  intro w.
  replace 555656 with (113564 + 442092)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 959867 with (75683 + 2 * 442092)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 4056: M pop12 (442092,) *)
  apply (pop12 442092 [66917; 12453; 6426; 694; 185; 122; 20; 0] 113564 75683 ((440050, 2) :: (1, 1) :: repeat (1, 2) 3277526 ++ (1858452, 2) :: (1, 1) :: repeat (1, 2) 20972654 ++ (9026498, 2) :: (1, 1) :: repeat (1, 2) 160223670 ++ (141986630, 2) :: (1, 1) :: repeat (1, 2) 1063064057 ++ (5278472388, 2) :: (1, 1) :: repeat (1, 2) 11736964962 ++ (122078095007, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1); closearith.
Qed.

(* CASCADE74eh: steps 4057-4063 of the CASCADE74 chain. *)
