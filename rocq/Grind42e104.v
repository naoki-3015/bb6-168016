Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 192). *)
Lemma NUM74X564 : 141986628 = 141986630 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
