Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 907). *)
Lemma NUM78X3268 : 87588090 = 87588092 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
