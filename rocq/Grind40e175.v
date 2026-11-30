Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 256). *)
Lemma NUM72X878 : 46102010 = 2 * 23051003 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
