Require Import Arith Lia.
Require Import Grind40h.
Lemma P72u3053 : 1 <= 2726067702.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P72s3030 : 8835224 + 2 <= 15124468.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
