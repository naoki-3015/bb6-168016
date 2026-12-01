Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 362). *)
Lemma NUM75X766 : 141004329 = 141004331 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
