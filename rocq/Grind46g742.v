(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78arp. *)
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
               Grind46g741.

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

Lemma CASCADE78arp : forall w,
  hsteps (HB [169485; 29793; 15047; 513; 328; 41; 14; 5] 236262 1 41776 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 950312 ++ (227975, 2) :: (1, 1) :: repeat (1, 2) 5080056 ++ (342484, 2) :: (1, 1) :: repeat (1, 2) 84903962 ++ (523282018, 2) :: (1, 1) :: repeat (1, 2) 1184348454 ++ (9418134959, 2) :: (1, 1) :: repeat (1, 2) 26316019268 ++ (40285902844, 2) :: (1, 1) :: repeat (1, 2) 200934202143 ++ (163962161359, 2) :: (1, 1) :: repeat (1, 2) 1034906998331 ++ (2267416180156, 2) :: (1, 1) :: repeat (1, 2) 7838800057222 ++ (2935927024185, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [169485; 29793; 15047; 513; 328; 41; 14; 5] 236263 1 41778 ((1, 1) :: repeat (1, 2) 950312 ++ (227975, 2) :: (1, 1) :: repeat (1, 2) 5080056 ++ (342484, 2) :: (1, 1) :: repeat (1, 2) 84903962 ++ (523282018, 2) :: (1, 1) :: repeat (1, 2) 1184348454 ++ (9418134959, 2) :: (1, 1) :: repeat (1, 2) 26316019268 ++ (40285902844, 2) :: (1, 1) :: repeat (1, 2) 200934202143 ++ (163962161359, 2) :: (1, 1) :: repeat (1, 2) 1034906998331 ++ (2267416180156, 2) :: (1, 1) :: repeat (1, 2) 7838800057222 ++ (2935927024185, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 236263 with (236262 + 1)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 41778 with (41776 + 2 * 1)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 31079: M pop12 (1,) *)
  apply (pop12 1 [169485; 29793; 15047; 513; 328; 41; 14; 5] 236262 41776 ((1, 1) :: repeat (1, 2) 950312 ++ (227975, 2) :: (1, 1) :: repeat (1, 2) 5080056 ++ (342484, 2) :: (1, 1) :: repeat (1, 2) 84903962 ++ (523282018, 2) :: (1, 1) :: repeat (1, 2) 1184348454 ++ (9418134959, 2) :: (1, 1) :: repeat (1, 2) 26316019268 ++ (40285902844, 2) :: (1, 1) :: repeat (1, 2) 200934202143 ++ (163962161359, 2) :: (1, 1) :: repeat (1, 2) 1034906998331 ++ (2267416180156, 2) :: (1, 1) :: repeat (1, 2) 7838800057222 ++ (2935927024185, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78arq: steps 31080-31080 of the CASCADE78 chain. *)
