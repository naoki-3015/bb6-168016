Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 152). *)
Lemma NUM74X320 : 462433966 = 2 * 160223668 + 141986630.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
