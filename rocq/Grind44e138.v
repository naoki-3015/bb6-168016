Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 222). *)
Lemma NUM76X416 : 232435979 = 2 * 116217988 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
