Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 638). *)
Lemma NUM78X4459 : 362533756 = 362533757 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
