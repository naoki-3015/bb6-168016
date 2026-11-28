Require Import Arith Lia.

(* NUM65X factored numeral identities (chunk 8). *)
Lemma NUM65X15 : 1043013384 = 1043013386 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
