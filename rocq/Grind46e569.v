Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 527). *)
Lemma NUM78X813 : 759743198 = 2 * 13695636 + 732351926.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
