(* ================================================================= *)
(* Phase 69: CASCADE69 segments CASCADE69bq. *)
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
               Grind37e131 Grind37e142 Grind37e153 Grind37e164 Grind37e92 Grind37e93 Grind37e94 Grind37e95 Grind37m2 Grind37m29 Grind37m5 Grind37g41.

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

Lemma CASCADE69bq : forall w,
  hsteps (HB [4118721; 517598; 138397; 82534; 11167; 1571; 839; 40; 14; 5] 25815868 1 41106489 ((7574654, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)
         (HB [41106489; 25815868; 4118721; 517598; 138397; 82534; 11167; 1571; 839; 40; 14; 5] 7574653 1 3 (repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1).
Proof.
  intro w.
  (* step 1982: sTUP *)
  apply (hsteps_trans _ (HC [4118721; 517598; 138397; 82534; 11167; 1571; 839; 40; 14; 5] 25815868 41106488 2 ((7574652, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    rewrite NUM69X257.
    rewrite NUM69X258.
    apply (sTUP [4118721; 517598; 138397; 82534; 11167; 1571; 839; 40; 14; 5] 25815868 41106489 7574654 2 ((1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); closearith.
  }
  (* step 1983: hGRIND_even 20553242 *)
  apply (hsteps_trans _ (HB [4118721; 517598; 138397; 82534; 11167; 1571; 839; 40; 14; 5] 25815867 1 41106488 ((2, 2) :: (7574652, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    rewrite NUM69X259.
    rewrite NUM69X260.
    apply (hGRIND_even 20553242 [4118721; 517598; 138397; 82534; 11167; 1571; 839; 40; 14; 5] 25815867 ((7574652, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); [exact P69u1983 | exact P69s1983].
  }
  (* step 1984: P TUP2_1 *)
  apply (hsteps_trans _ (HC [25815868; 4118721; 517598; 138397; 82534; 11167; 1571; 839; 40; 14; 5] 41106488 1 2 ((7574650, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    rewrite NUM69X261.
    rewrite NUM69X262.
    rewrite NUM69X263.
    apply (sTUP2_1 [4118721; 517598; 138397; 82534; 11167; 1571; 839; 40; 14; 5] 25815867 41106487 7574652 ((1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); closearith.
  }
  (* step 1985: P TDN *)
  apply (hsteps_trans _ (HB [25815868; 4118721; 517598; 138397; 82534; 11167; 1571; 839; 40; 14; 5] 41106488 1 4 ((7574650, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    apply (sTDN [25815868; 4118721; 517598; 138397; 82534; 11167; 1571; 839; 40; 14; 5] 41106488 ((7574650, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1).
  }
  (* step 1986: sTUP *)
  apply (hsteps_trans _ (HC [25815868; 4118721; 517598; 138397; 82534; 11167; 1571; 839; 40; 14; 5] 41106488 3 2 ((7574648, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    rewrite NUM69X264.
    apply (sTUP [25815868; 4118721; 517598; 138397; 82534; 11167; 1571; 839; 40; 14; 5] 41106488 4 7574650 2 ((1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); closearith.
  }
  (* step 1987: CLEANG_even 3787323 *)
  apply (hsteps_trans _ (HB [25815868; 4118721; 517598; 138397; 82534; 11167; 1571; 839; 40; 14; 5] 41106488 1 7574652 ((2, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    rewrite NUM69X265.
    rewrite NUM69X266.
    apply (CLEANG_even 3787323 [25815868; 4118721; 517598; 138397; 82534; 11167; 1571; 839; 40; 14; 5] 41106488 ((1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); exact P69s1987.
  }
  (* step 1988: P TRANS2_1 *)
  rewrite NUM69X267.
  rewrite NUM69X268.
  rewrite NUM69X269.
  apply (sTRANS2_1 [25815868; 4118721; 517598; 138397; 82534; 11167; 1571; 839; 40; 14; 5] 41106488 7574651 1 (repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); closearith.
Qed.

(* CASCADE69br: steps 1989-1989 of the CASCADE69 chain. *)
