Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 156). *)
Lemma NUM72X712 : 319398611 = 2 * 159699304 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
