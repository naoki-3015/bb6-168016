Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 637). *)
Lemma NUM78X4471 : 362533757 = S 362533756.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
