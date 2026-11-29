(* ================================================================= *)
(* Phase 68: CASCADE68 segments CASCADE68dc. *)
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
               Grind36g58.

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

Lemma CASCADE68dc : forall w,
  hsteps (HB [224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 217367 1 3 (repeat (1, 2) 926438 ++ (1674962, 2) :: (1, 1) :: repeat (1, 2) 9181944 ++ (6445160, 2) :: (1, 1) :: repeat (1, 2) 58702176 ++ (21381879, 2) :: (1, 1) :: repeat (1, 2) 389207052 ++ (857216150, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1)
         (HB [224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 1143805 1 1852879 ((1674962, 2) :: (1, 1) :: repeat (1, 2) 9181944 ++ (6445160, 2) :: (1, 1) :: repeat (1, 2) 58702176 ++ (21381879, 2) :: (1, 1) :: repeat (1, 2) 389207052 ++ (857216150, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1).
Proof.
  intro w.
  replace 1143805 with (217367 + 926438)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 1852879 with (3 + 2 * 926438)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 3516: M pop12 (926438,) *)
  apply (pop12 926438 [224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 217367 3 ((1674962, 2) :: (1, 1) :: repeat (1, 2) 9181944 ++ (6445160, 2) :: (1, 1) :: repeat (1, 2) 58702176 ++ (21381879, 2) :: (1, 1) :: repeat (1, 2) 389207052 ++ (857216150, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1); closearith.
Qed.

(* CASCADE68dd: steps 3517-3523 of the CASCADE68 chain. *)
