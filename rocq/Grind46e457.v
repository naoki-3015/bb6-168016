Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 426). *)
Lemma NUM78X1211 : 1343986294 = 1343986296 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
