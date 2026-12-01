Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 169). *)
Lemma NUM74X110 : 249067405 = 249067407 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
