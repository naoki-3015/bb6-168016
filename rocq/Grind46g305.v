(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78qy. *)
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
               Grind46s Grind46g304.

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

Lemma CASCADE78qy : forall w,
  hsteps (HB [52581; 7998; 955; 646; 112; 33; 19; 0] 424859 1 749525 (repeat (1, 2) 12323372 ++ (76714667, 2) :: (1, 1) :: repeat (1, 2) 190527760 ++ (777332044, 2) :: (1, 1) :: repeat (1, 2) 2473368558 ++ (13469150690, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [52581; 7998; 955; 646; 112; 33; 19; 0] 12748231 1 25396269 ((76714667, 2) :: (1, 1) :: repeat (1, 2) 190527760 ++ (777332044, 2) :: (1, 1) :: repeat (1, 2) 2473368558 ++ (13469150690, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  rewrite S78rqy1.
  rewrite S78rqy2.
  (* step 11991: M pop12 (12323372,) *)
  apply (pop12 12323372 [52581; 7998; 955; 646; 112; 33; 19; 0] 424859 749525 ((76714667, 2) :: (1, 1) :: repeat (1, 2) 190527760 ++ (777332044, 2) :: (1, 1) :: repeat (1, 2) 2473368558 ++ (13469150690, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); exact S78rqy3.
Qed.

(* CASCADE78qz: steps 11992-12047 of the CASCADE78 chain. *)
