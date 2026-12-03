Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 917). *)
Lemma NUM78X4310 : 85246441 = 85246443 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
