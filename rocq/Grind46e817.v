Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 750). *)
Lemma NUM78X746 : 225807550 = S 225807549.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
