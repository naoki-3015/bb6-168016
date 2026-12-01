Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 174). *)
Lemma NUM74X963 : 243950852 = 243950853 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
