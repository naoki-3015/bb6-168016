Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 58). *)
Lemma NUM71X87 : 129714791 = S 129714790.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
