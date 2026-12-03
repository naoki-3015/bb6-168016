Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 981). *)
Lemma NUM78X2170 : 65244874 = 65244876 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
