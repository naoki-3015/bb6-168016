Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 197). *)
Lemma NUM72X275 : 161636687 = 161636689 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
