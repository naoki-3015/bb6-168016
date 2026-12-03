Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 555). *)
Lemma NUM78X4184 : 693089940 = 693089942 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
