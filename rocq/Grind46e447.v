Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 417). *)
Lemma NUM78X1633 : 1412820265 = 1412820267 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
