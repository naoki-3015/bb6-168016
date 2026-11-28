Require Import Arith Lia.

(* NUM65X factored numeral identities (chunk 9). *)
Lemma NUM65X16 : 1043013382 = 1043013384 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
