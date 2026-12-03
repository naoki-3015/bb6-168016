Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 425). *)
Lemma NUM78X1206 : 1343986296 = 1343986298 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
