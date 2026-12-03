(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78qq. *)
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
               Grind46g296.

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

Lemma CASCADE78qq : forall w,
  hsteps (HB [52581; 7998; 955; 646; 112; 33; 19; 0] 95264 1 90333 (repeat (1, 2) 329595 ++ (1341412, 2) :: (1, 1) :: repeat (1, 2) 10981961 ++ (31732783, 2) :: (1, 1) :: repeat (1, 2) 79397487 ++ (1158387566, 2) :: (1, 1) :: repeat (1, 2) 2473368558 ++ (13469150690, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [52581; 7998; 955; 646; 112; 33; 19; 0] 424859 1 749523 ((1341412, 2) :: (1, 1) :: repeat (1, 2) 10981961 ++ (31732783, 2) :: (1, 1) :: repeat (1, 2) 79397487 ++ (1158387566, 2) :: (1, 1) :: repeat (1, 2) 2473368558 ++ (13469150690, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 424859 with (95264 + 329595)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 749523 with (90333 + 2 * 329595)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 11959: M pop12 (329595,) *)
  apply (pop12 329595 [52581; 7998; 955; 646; 112; 33; 19; 0] 95264 90333 ((1341412, 2) :: (1, 1) :: repeat (1, 2) 10981961 ++ (31732783, 2) :: (1, 1) :: repeat (1, 2) 79397487 ++ (1158387566, 2) :: (1, 1) :: repeat (1, 2) 2473368558 ++ (13469150690, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78qr: steps 11960-11966 of the CASCADE78 chain. *)
