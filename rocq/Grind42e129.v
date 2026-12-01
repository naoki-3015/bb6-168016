Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 214). *)
Lemma NUM74X655 : 85359537 = 2 * 42679767 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
