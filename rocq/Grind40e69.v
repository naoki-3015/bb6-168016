Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 160). *)
Lemma NUM72X381 : 273761857 = 273761859 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
