(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78as. *)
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
               Grind46g26.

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

Lemma CASCADE78as : forall w,
  hsteps (HB [13529; 2489; 1604; 185; 122; 20; 0] 20054 1 36494 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 128216 ++ (475220, 2) :: (1, 1) :: repeat (1, 2) 1643438 ++ (8921055, 2) :: (1, 1) :: repeat (1, 2) 28670536 ++ (677535732, 2) :: (1, 1) :: repeat (1, 2) 1509873968 ++ (55113604791, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [13529; 2489; 1604; 185; 122; 20; 0] 20056 1 36497 (repeat (1, 2) 128216 ++ (475220, 2) :: (1, 1) :: repeat (1, 2) 1643438 ++ (8921055, 2) :: (1, 1) :: repeat (1, 2) 28670536 ++ (677535732, 2) :: (1, 1) :: repeat (1, 2) 1509873968 ++ (55113604791, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  (* step 1274: M pop12 (1,) *)
  apply (hsteps_trans _ (HB [13529; 2489; 1604; 185; 122; 20; 0] 20055 1 36496 ((1, 1) :: repeat (1, 2) 128216 ++ (475220, 2) :: (1, 1) :: repeat (1, 2) 1643438 ++ (8921055, 2) :: (1, 1) :: repeat (1, 2) 28670536 ++ (677535732, 2) :: (1, 1) :: repeat (1, 2) 1509873968 ++ (55113604791, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)).
  {
    apply (pop12 1 [13529; 2489; 1604; 185; 122; 20; 0] 20054 36494 ((1, 1) :: repeat (1, 2) 128216 ++ (475220, 2) :: (1, 1) :: repeat (1, 2) 1643438 ++ (8921055, 2) :: (1, 1) :: repeat (1, 2) 28670536 ++ (677535732, 2) :: (1, 1) :: repeat (1, 2) 1509873968 ++ (55113604791, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
  }
  (* step 1275: P POP *)
  apply (sPOP1 [13529; 2489; 1604; 185; 122; 20; 0] 20055 36496 (repeat (1, 2) 128216 ++ (475220, 2) :: (1, 1) :: repeat (1, 2) 1643438 ++ (8921055, 2) :: (1, 1) :: repeat (1, 2) 28670536 ++ (677535732, 2) :: (1, 1) :: repeat (1, 2) 1509873968 ++ (55113604791, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78at: steps 1276-1276 of the CASCADE78 chain. *)
