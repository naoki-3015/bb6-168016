Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 948). *)
Lemma NUM78X1803 : 76714661 = 76714663 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
