Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 853). *)
Lemma NUM78X3171 : 113990294 = 113990296 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
