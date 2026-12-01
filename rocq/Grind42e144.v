Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 228). *)
Lemma NUM74X336 : 78674486 = 78674488 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
