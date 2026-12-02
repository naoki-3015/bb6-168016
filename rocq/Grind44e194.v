Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 273). *)
Lemma NUM76X520 : 126740798 = 2 * 1034026 + 124672746.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
