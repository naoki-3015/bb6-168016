Require Import Arith Lia.

(* NUM77X factored numeral identities (chunk 27). *)
Lemma NUM77X21 : 215795944652 = 2 * 107897972325 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
