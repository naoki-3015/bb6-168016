Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 703). *)
Lemma NUM78X531 : 271052974 = S 271052973.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
