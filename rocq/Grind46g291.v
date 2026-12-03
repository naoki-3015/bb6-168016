(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78qh. *)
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
               Grind46s Grind46g290.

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

Lemma CASCADE78qh : forall w,
  hsteps (HB [10981961; 2000604; 329595; 169747; 39707; 28719; 6435; 3238; 49; 14; 5] 16370042 1 4744158 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 37326663 ++ (80498266, 2) :: (1, 1) :: repeat (1, 2) 1236684277 ++ (18415887808, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [10981961; 2000604; 329595; 169747; 39707; 28719; 6435; 3238; 49; 14; 5] 16370043 1 4744160 ((1, 1) :: repeat (1, 2) 37326663 ++ (80498266, 2) :: (1, 1) :: repeat (1, 2) 1236684277 ++ (18415887808, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  rewrite S78rqh1.
  rewrite S78rqh2.
  (* step 11758: M pop12 (1,) *)
  apply (pop12 1 [10981961; 2000604; 329595; 169747; 39707; 28719; 6435; 3238; 49; 14; 5] 16370042 4744158 ((1, 1) :: repeat (1, 2) 37326663 ++ (80498266, 2) :: (1, 1) :: repeat (1, 2) 1236684277 ++ (18415887808, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); exact S78rqh3.
Qed.

(* CASCADE78qi: steps 11759-11759 of the CASCADE78 chain. *)
