Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 206). *)
Lemma NUM74X647 : 93611616 = 93611617 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
