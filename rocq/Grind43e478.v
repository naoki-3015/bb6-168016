Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 529). *)
Lemma NUM75X1618 : 40985000 = 2 * 3528708 + 33927584.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
