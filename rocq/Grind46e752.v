Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 692). *)
Lemma NUM78X2367 : 278759607 = 278759606 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
