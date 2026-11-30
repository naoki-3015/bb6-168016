Require Import Arith Lia.
Require Import Grind40h.
Lemma P72s5199 : 5420209111 + 1 <= 11147023756.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P72s6525 : 23051003 <= 23300501.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
