Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 288). *)
Lemma NUM76X253 : 115257758 = 2 * 38254746 + 38748266.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
