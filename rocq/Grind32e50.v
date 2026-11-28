Require Import Arith Lia.

(* NUM64X factored numeral identities (chunk 54). *)
Lemma NUM64X382 : 56957925 = 2 * 28478961 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
