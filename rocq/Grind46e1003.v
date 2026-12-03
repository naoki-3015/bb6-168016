Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 918). *)
Lemma NUM78X4311 : 85246439 = 85246441 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
