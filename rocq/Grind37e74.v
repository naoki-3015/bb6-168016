Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 165). *)
Lemma NUM69X453 : 50931783 = 2 * 2452373 + 46027037.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
