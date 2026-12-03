Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 893). *)
Lemma NUM78X696 : 95536286 = 95536287 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
