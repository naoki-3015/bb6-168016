Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 500). *)
Lemma NUM78X3151 : 840830593 = 840830595 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
