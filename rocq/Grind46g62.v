(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78dc. *)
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
               Grind46g61.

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

Lemma CASCADE78dc : forall w,
  hsteps (HB [117909; 72244; 11491; 6557; 1335; 735; 211; 111; 35; 20; 0] 2749 1 3 (repeat (1, 2) 240790 ++ (130473, 2) :: (1, 1) :: repeat (1, 2) 1399360 ++ (143968, 2) :: (1, 1) :: repeat (1, 2) 9012836 ++ (8662478, 2) :: (1, 1) :: repeat (1, 2) 59688368 ++ (558158994, 2) :: (1, 1) :: repeat (1, 2) 1509873968 ++ (55113604791, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [117909; 72244; 11491; 6557; 1335; 735; 211; 111; 35; 20; 0] 243539 1 481583 ((130473, 2) :: (1, 1) :: repeat (1, 2) 1399360 ++ (143968, 2) :: (1, 1) :: repeat (1, 2) 9012836 ++ (8662478, 2) :: (1, 1) :: repeat (1, 2) 59688368 ++ (558158994, 2) :: (1, 1) :: repeat (1, 2) 1509873968 ++ (55113604791, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 243539 with (2749 + 240790)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 481583 with (3 + 2 * 240790)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 3211: M pop12 (240790,) *)
  apply (pop12 240790 [117909; 72244; 11491; 6557; 1335; 735; 211; 111; 35; 20; 0] 2749 3 ((130473, 2) :: (1, 1) :: repeat (1, 2) 1399360 ++ (143968, 2) :: (1, 1) :: repeat (1, 2) 9012836 ++ (8662478, 2) :: (1, 1) :: repeat (1, 2) 59688368 ++ (558158994, 2) :: (1, 1) :: repeat (1, 2) 1509873968 ++ (55113604791, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78dd: steps 3212-3217 of the CASCADE78 chain. *)
